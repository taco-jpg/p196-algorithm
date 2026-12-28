return function inspectCurrentPacking(s, donor, H, T) {
 const out=[], f=s.files, p=s.plan, c=s.cfg, n=s.counts;
 const canon=x=>JSON.stringify(x===undefined?{undefined:true}:x&&typeof x==="object"?Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])):x);
 const brief=x=>{const z=canon(x);return z.length>400?{serialized:H.pinText(z)}:x===undefined?{undefined:true}:x;};
 const eq=(id,a,b)=>out.push({id,pass:canon(a)===canon(b),actual:brief(a),expected:brief(b)});
 const yes=(id,a)=>eq(id,!!a,true);
 const has=(path,text,label)=>yes("operative/"+path+"/"+label,f[path].raw.includes(text));
 const pin=(x)=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const J=path=>JSON.parse(f[path].raw);
 try {
  for(const [path,file] of Object.entries(f)) if(typeof file.raw==="string")eq("whole_current_identity/"+path,H.pinText(file.raw),pin(file.pin));
  for(const [key,path] of Object.entries(s.plan_field_files))eq("plan_digest/"+key,p[key],f[path].pin.sha256);
  eq("plan_budget_digest",p.first_attempt_budget_sha256,f["metadata/first_attempt_budget.json"].pin.sha256);
  eq("plan_json_object",J("plan.json"),p);
  eq("source_unchanged",f["compile_source/"+c.name+".lean.txt"].pin,c.source);
  for(const [k,v] of Object.entries({accepted_dependencies:14,required_dependencies:14,pending_full_dependencies:0,target_closure:15,physical_import_paths:28,protected_paths:38,distinct_payloads:38,prospective_compile_protection_entries:39,prospective_official_protection_entries:61,checkout_payload_count:23,checkout_payload_bytes:1643229,checkout_maximum_payload_bytes:800836,endpoint_count:10,module_count:1}))eq("plan_scope/"+k,p[k],v);
  eq("plan_endpoints",p.endpoints,c.endpoints);eq("plan_source",[p.source_bytes,p.source_sha256,p.source_git_blob],[c.source.bytes,c.source.sha256,c.source.git_blob]);
  const req=J("requirements.json"),inv=J("compile_source/harness/import_inventory.json"),src=J("reference/accepted_source_inventory.json"),acc=J("accepted_imports.json"),ex=J("compile_source/harness/execution_inputs.json"),ix=J("checkout_payload_index.json");
  eq("requirements_status",req.status,"BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS");eq("requirements_pending",req.source_api_review_pending,false);
  eq("requirements_counts",[req.accepted_dependencies,req.target_closure,req.required_paths,req.distinct_payloads],[14,15,38,38]);
  eq("requirements_actual_counts",[req.destinations.length,Object.keys(req.contents).length,new Set(req.destinations.map(x=>x.path)).size],[38,38,38]);
  eq("requirements_required_bytes",req.required_bytes,req.destinations.reduce((a,x)=>a+x.bytes,0));
  eq("requirements_unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((a,x)=>a+x.bytes,0));
  for(const row of req.destinations){const v=req.contents[row.content_key];yes("destination_content_exists/"+row.path,!!v);if(v)eq("destination_content/"+row.path,[row.sha256,row.bytes,row.content_key],[v.sha256,v.bytes,v.sha256]);}
  eq("inventory_scope",[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure,inv.modules.length],[14,14,0,15,14]);
  eq("inventory_direct",inv.direct_p196_imports,c.direct_imports);
  eq("source_inventory_scope",[src.status,src.accepted_import_module_count,src.pending_import_module_count,src.target_closure_module_count],["FROZEN_14_ACCEPTED_SOURCE_OBJECT_PAIRS",14,0,15]);
  eq("source_inventory_rows",src.modules,inv.modules);
  eq("accepted_inventory_sha",acc.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
  eq("runtime_inventory_sha",inv.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
  eq("accepted_receipt_scope",[acc.schema,acc.status,acc.accepted_dependency_modules,acc.target_closure_modules,acc.protected_files.length],["p196-candidate110-seven-cell-accepted-imports-v1","FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS",14,15,28]);
  const prior=JSON.parse(donor.files["reference/accepted_source_inventory.json"].raw).modules;
  eq("inherited_Core13_pairs",src.modules.filter(x=>x.module!==c.direct_imports[0]),prior);
  eq("additional_pair",src.modules.find(x=>x.module===c.direct_imports[0]),s.additional_row);
  const pairPaths=[];
  for(const row of inv.modules)for(const role of ["source","object"])pairPaths.push({path:req.workspace_root+"/"+row[role],bytes:row[role+"_bytes"],sha256:row[role+"_sha256"]});
  eq("accepted_28_physical_paths",acc.protected_files,pairPaths);
  const byName=new Map(inv.modules.map(x=>[x.module,x]));const visited=new Set();const visit=name=>{if(visited.has(name))return;visited.add(name);const row=byName.get(name);if(row)for(const d of row.direct_p196_imports)visit(d);};
  c.direct_imports.forEach(visit);eq("transitive_exact_14_closure",[...visited].sort(),[...byName.keys()].sort());
  eq("execution_inputs_scope",[ex.status,ex.dependency_count,ex.complete_closure_count,ex.source_api_review_pending],["FROZEN_ACCEPTED_IMPORTS_ONLY",14,15,false]);
  eq("execution_requirements_digest",ex.requirements_sha256,f["requirements.json"].pin.sha256);
  eq("execution_inventory_digest",ex.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].pin.sha256);
  eq("execution_38_map",ex.protected_files,req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256})));
  eq("official_fixed_map",s.official_shape.original_fixed_files,ex.protected_files);
  eq("official_counts",[s.official_shape.original_fixed_count,s.official_shape.newly_bound_count,s.official_shape.expected_complete_count],[38,23,61]);
  eq("official_unique61",new Set([...s.official_shape.original_fixed_files,...s.official_shape.newly_bound_paths].map(x=>x.path)).size,61);
  eq("checkout_counts",[ix.entry_count,ix.entries.length,ix.total_payload_bytes,ix.maximum_payload_bytes],[23,23,1643229,800836]);
  eq("checkout_totals",[ix.entries.reduce((a,x)=>a+x.bytes,0),Math.max(...ix.entries.map(x=>x.bytes))],[1643229,800836]);
  eq("checkout_requirements",ix.origin_requirements,f["requirements.json"].pin);
  eq("checkout_tree",T(ix.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree,ix.git_tree);
  for(const row of ix.entries)eq("checkout_alias/"+row.sha256,f["checkout_payloads/"+row.sha256].pin,pin(row));
  const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob");
  eq("checkout_exact_direct_bodies",ix.entries.map(x=>x.sha256).sort(),gitRows.map(x=>x.sha256).sort());
  const parent=J("history/parent_source_inventory.json");
  eq("parent_identity",[parent.commit,parent.source_commit,parent.prefix,parent.source_file_count,parent.files.length],[c.source_commit,c.source_commit,c.source_prefix,8,8]);
  eq("parent_plan",[p.compile_preparation_commit,p.parent_source_prefix,p.parent_source_files,p.parent_source_inventory_sha256],[c.source_commit,c.source_prefix,8,f["history/parent_source_inventory.json"].pin.sha256]);
  for(const row of parent.files)eq("parent_alias/"+row.path,f["prepared_source/"+row.path].pin,pin(row));
  eq("compile_materialization_count",p.compile_source_files.length,7);
  for(const row of p.compile_source_files)eq("compile_materialization/"+row.path,f["compile_source/"+row.path].pin,pin(row));
  for(const root of ["source_api","Root_source_api"]){const d=s.contracts[root],actual=J(d.actual_review.path);for(const [key,value]of Object.entries(d.required_fields))eq("current_source_API_binding/"+root+"/"+key,actual[key],value);}
  const ep=J("compile_source/harness/endpoint_plan.json");eq("endpoint_plan",ep.endpoints.map(x=>x.qualified_name),c.endpoints);
  eq("endpoint_plan_names",ep.endpoints.map(x=>x.name),c.endpoints.map(x=>x.split(".").pop()));
  eq("separate_parity_FULL_digest",[p.parity_FULL_commit,p.parity_FULL_review_sha256],[c.parity_FULL.commit,c.parity_FULL.record.sha256]);
  eq("separate_parity_source",f["reference/accepted_parity_source.lean"].pin,c.parity_source);
  eq("separate_parity_object_alias",f["reference/accepted_parity_object.olean"].pin,c.parity_object);
  eq("current_FULL_contract_descriptor",s.contracts.accepted_parity.actual_review,s.binding.parity_FULL_review);
  const compiler="compile_source/harness/compile_new_module.py",installer="install_new_source.py",restore="restore_inputs.py",guard="require_actual_dependencies.py",official="official/run_same_object.py",coord="run_first_compile.py";
  for(const [path,tokens]of [
   [compiler,[f["accepted_imports.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,'data["accepted_dependency_modules"]!=14 or data["target_closure_modules"]!=15','len(rows)!=28 or len({row["path"] for row in rows})!=28','len(rows)!=38 or len({row["path"] for row in rows})!=38','"-j1"','"-DwarningAsError=true"','resource.RLIMIT_AS,(8*1024**3,8*1024**3)']],
   [installer,[f["compile_source/first_compile_contract.json"].pin.sha256,s.compile_contract.status,c.source_commit,"contract['protected_paths']==38"]],
   [restore,[f["requirements.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,ix.git_tree,"== 5214","len(index['entries']) == 23","index['entry_count'] == 23","index['total_payload_bytes'] == 1643229","index['maximum_payload_bytes'] == 800836","len(contents) == int('38')","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15",req.status]],
   [guard,[s.contracts.source_api.required_fields.schema,s.contracts.Root_source_api.required_fields.schema,"root_review['independent_review']","source_review['source_namespace']","source_review['ordered_endpoints'] == root_review['ordered_endpoints'] == plan['endpoints']","source_review['source_status'] == 'UNCOMPILED'","parity_full['schema'] == parity_contract['required_schema']","parity_full['status'] == parity_contract['required_status']","selected(parity_full, item['path'])","FROZEN_14_ACCEPTED_SOURCE_OBJECT_PAIRS","len(import_receipt['protected_files']) == 28","len(git_rows) == 23",req.status,"PASS_EXACT_ACCEPTED_CORE_AND_PARITY_IMPORT_BINDING"]],
   [official,[c.source.sha256,"SOURCE_BYTES = 8116","review['endpoint_count'] == 10","inventory['accepted_dependency_modules'] == 14","inventory['prospective_total_module_closure'] == 15","len(inputs['protected_files']) == int('38')","len(original) == int('39')","len(before) == int('61')","{'official_kernel_replay': 120, 'imported_axiom_audit': 60}"]],
   [coord,[f["plan.json"].pin.sha256,"PROTECTED_COUNT = int('38')","CORE_IMPORT_COUNT = int('14')","TARGET_CLOSURE_COUNT = int('15')","PARENT_SOURCE_COUNT = int('8')",JSON.stringify(c.direct_imports),JSON.stringify(c.endpoints),p.status,"parent_inventory['commit'] == plan['compile_preparation_commit']","parent_inventory['prefix'] == plan['parent_source_prefix']","review['decoder_source_reviewed'] is True","--seconds', '120', '--stack-kib', '262144'"]]
  ])tokens.forEach((token,i)=>has(path,token,"current_discriminator_"+i));
  eq("unchanged_official_helper",f["official/replay_owned_module.py"].pin,donor.files["official/replay_owned_module.py"].pin);
  for(const x of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){eq("bootstrap_original/"+x,f[x].pin,donor.files[x].pin);eq("bootstrap_alias/"+x,f["helpers/"+x].pin,f[x].pin);}
  for(const [key,v]of Object.entries({compiler_timeout_seconds:120,kernel_timeout_seconds:120,fresh_axiom_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:10,old_import_compiles:0,old_proof_replays:0}))eq("resource_or_counter/"+key,p[key],v);
  const wf=f["workflow.yml.draft"].raw;
  for(const t of [c.branch,c.package,c.source_prefix,c.workflow_path,"cancel-in-progress: false","persist-credentials: false","contents: read","actions: read","timeout-minutes: 45"])yes("workflow/"+t,wf.includes(t));
  yes("workflow_no_write_permissions",!/\b(contents|actions|packages|issues|pull-requests): write\b/.test(wf));
  const projection=J("owned_decoder/role_projection.json"),bc=J("owned_decoder/binding_contract.json"),intake=J("original_intake_contract.json"),stdout=J("stdout_export_contract.json");
  eq("37_roles_counts",[projection.role_count,projection.roles.length,bc.role_count,bc.roles.length,intake.role_count,stdout.role_count,stdout.roles.length],[37,37,37,37,37,37,37]);
  eq("37_unique_roles",new Set(projection.roles.map(x=>x.role)).size,37);
  eq("37_unique_paths",new Set(projection.roles.map(x=>x.canonical_expected_path)).size,37);
  for(let i=0;i<37;i++){const row=projection.roles[i];
   eq("role_projection/"+i,[row.index,bc.roles[i].role,bc.roles[i].javascript_path_expression,stdout.roles[i].role,stdout.roles[i].python_path_expression,stdout.roles[i].python_root],[i,row.role,row.javascript_expression,row.role,row.python_expression,row.python_root]);
   has("owned_decoder/decode_owned_original.js","['"+row.role+"',"+row.javascript_expression+"]","role_"+i);
   has("print_retained_diagnostics.py","('"+row.role+"', "+row.python_expression+", "+row.python_root+")","role_"+i);
  }
  for(const [label,v]of [["binding",bc],["intake",intake],["stdout",stdout]]) {
   eq(label+"_bounds",[v.maximum_file_bytes,v.maximum_total_bytes,v.maximum_original_utf8_bytes,v.chunk_bytes],[4194304,16777216,67108864,3072]);
   eq(label+"_decoder_identity",pin(v.decoder),f["owned_decoder/decode_owned_original.js"].pin);
   eq(label+"_protocol",v.protocol,projection.protocol);
  }
  eq("decoder_scope",[bc.scope.accepted_dependencies,bc.scope.required_dependencies,bc.scope.prospective_target_closure,bc.scope.pending_FULL_dependencies,bc.scope.endpoint_count],[14,14,15,0,10]);
  eq("decoder_order",bc.scope.endpoints,c.endpoints);eq("intake_order",intake.endpoints,c.endpoints);eq("stdout_order",stdout.endpoints,c.endpoints);
  yes("intake_ten_endpoints",intake.sequence[5].includes("ten-endpoint"));eq("intake_separate_scope_budget",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
  eq("intake_observer_bound",intake.bounded_predecoder_metadata_gate.maximum_headers,2);eq("intake_header_bytes",intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,8192);
  eq("stdout_dependency_rows",stdout.current_genuine_FULL_dependencies,inv.modules.map(x=>({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256})));
  eq("stdout_current_stages",stdout.source_stages,{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:10});
  eq("dispatch_count",s.dispatch.bindings.length,27);
  for(const row of s.dispatch.bindings)if(row.path==="source_manifest.json"){eq("dispatch_manifest_cycle",row.identity,null);eq("dispatch_manifest_runtime",row.binding,"RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED");}else eq("dispatch/"+row.field,row.identity,f[row.path].pin);
  eq("derivative_count",[s.derivations.program_count,s.derivations.changed_programs,s.derivations.unchanged_programs,s.derivations.operation_count,s.derivations.substitution_count],[10,9,1,121,192]);
  for(const rec of s.derivations.records){eq("derivative_current/"+rec.path,rec.current,f[rec.path].pin);eq("derivative_donor/"+rec.path,pin(rec.donor),donor.files[rec.path].pin);let prev=pin(rec.donor);
   for(let i=0;i<rec.stages.length;i++){const st=rec.stages[i];eq("derivative_stage_chain/"+rec.path+"/"+i,st.before||st.donor,prev);eq("derivative_inverse_receipt/"+rec.path+"/"+i,st.inverse_exact,true);prev=st.after||st.result;}
   eq("derivative_final/"+rec.path,prev,rec.current);
  }
  eq("derivative_operation_sum",s.derivations.records.reduce((a,x)=>a+x.operation_count,0),121);eq("derivative_substitution_sum",s.derivations.records.reduce((a,x)=>a+x.substitution_count,0),192);
  const boundary=J("source_only_boundary.json");
  for(const [key,value]of Object.entries(boundary))if(/(_calls|_activations)$/.test(key))eq("no_subject/"+key,value,0);
  for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_object"])eq("actual_unbound/"+k,boundary[k],null);
  eq("target_uncompiled",[p.target_compiled,p.full_kernel_acceptance,boundary.full_kernel_acceptance,p.execution_authorized],[false,false,false,false]);
  eq("mathematical_limits",[p.current_mathematical_scope.canonical_DFA_binding_established,p.current_mathematical_scope.numeric_encoding_bridge_included,p.current_mathematical_scope.terminal_labels_or_safe_closed_monitor_established,p.current_mathematical_scope.physical_step_claim],[false,false,false,false]);
 } catch(error){out.push({id:"metadata_checker_exception",pass:false,error:String(error)});}
 return {schema:"p196.packing8116.current_operational_static_checks.v1",scope:"Current bytes, exact derived metadata and consumed discriminator bindings only",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,subject_calls:0,old_source_proof_or_finite_predicate_replays:0,prior_FULL_consumption_checks_adopted:48,derivative_operations_reexecuted:0};
};