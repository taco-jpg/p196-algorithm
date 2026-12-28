function checkThirdPreimageCurrentBindings(s,donor,inputs,parent,H,checkpoint){
 const f=s.files,o=s.objects,c=s.config,checks=[],J=p=>o[p]??JSON.parse(f[p].raw),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>f[p]?.pin,txt=p=>f[p]?.raw||"";
 const record=(id,ok,actual,expected)=>{checks.push({id,pass:!!ok,actual,expected});if(checkpoint)checkpoint(checks);return !!ok;};
 const eq=(id,a,b)=>record(id,same(a,b),a,b),has=(id,p,t)=>record(id,txt(p).includes(t),{path:p,required_text:t},true);
 const plan=J("plan.json"),req=J("requirements.json"),inventory=J("reference/accepted_source_inventory.json"),harnessInventory=J("compile_source/harness/import_inventory.json"),accepted=J("accepted_imports.json"),execution=J("compile_source/harness/execution_inputs.json"),endpoint=J("compile_source/harness/endpoint_plan.json"),shape=J("expected_official_protection_shape.json"),contract=J("compile_source/first_compile_contract.json"),checkout=J("checkout_payload_index.json"),transport=J("checkout_transport_contract.json"),binding=J("dependency_binding.json"),acceptance=J("acceptance_contracts.json"),projection=J("owned_decoder/role_projection.json"),decoder=J("owned_decoder/binding_contract.json"),stdout=J("stdout_export_contract.json"),intake=J("original_intake_contract.json");
 eq("unchanged_source_pin",pin("compile_source/"+c.name+".lean.txt"),c.source);
 record("unchanged_source_raw_alias",txt("compile_source/"+c.name+".lean.txt")===inputs.source.raw,c.source,"exact saved source; no finite evaluation");
 eq("current_peer_pin",pin("compile_source/independent_source_API_review.json"),inputs.source_API.pin);
 eq("current_Root_pin",pin("reference/current_Root_source_API_review.json"),inputs.Root_source_API.pin);
 eq("current_finite_budget_pin",pin("reference/current_Root_finite_budget_reservation.json"),inputs.Root_budget.pin);
 for(const[k,v]of Object.entries(c.source_API_selectors))eq("peer_selector:"+k,inputs.source_API.data[k],v);
 for(const[k,v]of Object.entries(c.Root_source_API_selectors))eq("Root_selector:"+k,inputs.Root_source_API.data[k],v);
 eq("Root_peer_commit_binding",inputs.Root_source_API.data.peer.commit,c.source_API_commit);
 eq("Root_peer_identity_binding",inputs.Root_source_API.data.peer.record,c.source_API);
 eq("distinct_source_API_authorities",c.source_API.git_blob!==c.Root_source_API.git_blob,true);
 eq("Root_finite_three_bounds",[inputs.Root_budget.data.limits.compile_timeout_seconds,inputs.Root_budget.data.limits.kernel_timeout_seconds,inputs.Root_budget.data.limits.axiom_audit_timeout_seconds],[600,600,60]);
 eq("Root_target_module",inputs.Root_budget.data.module,c.module);
 eq("Root_reservation_inert",inputs.Root_budget.data.activation_authorized,false);
 eq("actual_tuple_null",Object.values(c.actual).every(v=>v===null),true);
 const donorInventory=JSON.parse(donor["reference/accepted_source_inventory.json"].raw);
 eq("Core13_module_inventory_count",inventory.modules.length,13);eq("Core13_unique_modules",new Set(inventory.modules.map(x=>x.module)).size,13);
 for(let i=0;i<inventory.modules.length;i++)for(const k of ["module","source","object","source_sha256","object_sha256","source_bytes","object_bytes"])eq("unchanged_accepted_row:"+i+":"+k,inventory.modules[i][k],donorInventory.modules[i][k]);
 eq("closure14",inventory.target_closure_module_count,14);eq("pending_imports0",inventory.pending_import_module_count,0);
 eq("direct_import_source_inventory",inventory.direct_p196_imports,[c.direct_import]);eq("direct_import_harness_inventory",harnessInventory.direct_p196_imports,[c.direct_import]);
 eq("harness_import_inventory_rows",harnessInventory.modules,inventory.modules);
 const expectedPairs=inventory.modules.flatMap(row=>["source","object"].map(role=>({path:"/workspace/scratch/41adaf5a294f/"+row[role],sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]})));
 eq("accepted26exactpairs",accepted.protected_files,expectedPairs);eq("accepted_receipt_operative_schema",accepted.schema,"p196-candidate110-seven-cell-accepted-imports-v1");eq("accepted_receipt_status",accepted.status,"FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 eq("strict_restoration_status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");eq("requirements_not_pending",req.source_api_review_pending,false);
 eq("restoration_counts",[req.accepted_dependencies,req.target_closure,req.required_paths,req.distinct_payloads],[13,14,35,35]);
 eq("unique_destinations",new Set(req.destinations.map(x=>x.path)).size,35);eq("distinct_contents",Object.keys(req.contents).length,35);
 eq("restoration_total_bytes",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));eq("restoration_unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 for(const row of req.destinations){const item=req.contents[row.content_key];eq("content_key:"+row.path,row.content_key,row.sha256);eq("content_size:"+row.path,item?.bytes,row.bytes);eq("content_digest:"+row.path,item?.sha256,row.sha256);record("content_kind:"+row.path,["git_blob","artifact_member","runtime_manifest_field"].includes(item?.kind),item?.kind,"accepted exact transport kind");}
 eq("execution_protection_map",execution.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 eq("execution_status",execution.status,"FROZEN_ACCEPTED_IMPORTS_ONLY");eq("compile_protection_union_count",execution.protected_files.length+1,36);
 eq("official_original_map",shape.original_fixed_files,execution.protected_files);eq("official58_shape",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
 eq("official_unique_paths",new Set(shape.original_fixed_files.map(x=>x.path).concat(shape.newly_bound_paths.map(x=>x.path))).size,58);
 eq("official_unknown_actual_values",shape.newly_bound_paths.every(x=>x.sha256===null&&x.bytes===null),true);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq("checkout20",gitRows.length,20);eq("checkout_current_contents",checkout.entries,gitRows);eq("checkout_total_bytes",checkout.total_payload_bytes,2685619);eq("checkout_maximum",checkout.maximum_payload_bytes,1442482);
 eq("checkout_tree",[checkout.git_tree,transport.checkout.git_tree,plan.checkout_payload_tree],[c.checkout.tree,c.checkout.tree,c.checkout.tree]);
 for(const row of gitRows)eq("checkout_alias:"+row.sha256,pin("checkout_payloads/"+row.sha256),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 eq("transport35paths35bodies",[transport.current_records.paths,transport.current_records.payloads],[35,35]);
 eq("transport_scoped_two_endpoints",transport.endpoint_count,2);
 for(const [p,key]of [["compile_source/harness/endpoint_plan.json","endpoint_count"],["compile_source/first_compile_contract.json","endpoint_count"],["plan.json","endpoint_count"],["stdout_export_contract.json","endpoint_count"],["original_intake_contract.json","endpoint_count"]])eq("two_endpoints:"+p,J(p)[key],2);
 eq("endpoint_names",endpoint.endpoints.map(x=>x.qualified_name),c.endpoints);eq("endpoint_shorts",endpoint.endpoints.map(x=>x.name),c.short_endpoints);
 for(const [p,values]of [["plan.json",plan.endpoints],["compile_source/first_compile_contract.json",contract.endpoints],["stdout_export_contract.json",stdout.endpoints],["original_intake_contract.json",intake.endpoints],["owned_decoder/binding_contract.json",decoder.scope.endpoints]])eq("endpoint_order:"+p,values,c.endpoints);
 eq("fresh_audit_query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep+"\n").join(""));
 eq("target_source_not_rewritten_for_audit",plan.target_source_modified_for_audit,false);eq("target_print_count",plan.target_axiom_print_commands,2);eq("no_new_target_prints",plan.new_target_axiom_print_commands_added,0);
 eq("plan_stage_bounds",[plan.first_timeout_seconds,plan.official_timeout_by_stage.official_kernel_replay,plan.official_timeout_by_stage.imported_axiom_audit],[600,600,60]);
 eq("enclosing_child_bounds",[plan.compile_child_outer_timeout_seconds,plan.official_child_outer_timeout_seconds],[660,720]);eq("scheduled_target_budget",plan.scheduled_proof_stage_budget_seconds,1260);
 eq("exact_compiler_arguments",plan.compiler_command,["python3","-B",c.runtime+"/harness/compile_new_module.py",c.module,"--group",c.name,"--seconds","600","--stack-kib","262144"]);
 eq("strict_resources",[plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[8589934592,1,262144,true]);
 eq("unmeasured_resources",plan.resource_measurements,null);eq("workflow_enclosing_minutes",plan.workflow_timeout_minutes,75);
 eq("Root_budget_reference",plan.Root_finite_budget_reservation,c.Root_budget);
 eq("parent_inventory_exact",J("history/parent_source_inventory.json"),parent);
 eq("parent_inventory_commit",parent.commit,c.source_commit);eq("parent_inventory_prefix",parent.prefix,c.source_prefix);eq("parent_inventory23",parent.files.length,23);
 has("coordinator_parent_commit","run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']");
 has("coordinator_parent_prefix_count","run_first_compile.py","parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 23");
 has("workflow_actual_parent_sparse_path","workflow.yml.draft","            "+c.source_prefix+"\n");
 has("workflow_current_package_sparse_path","workflow.yml.draft","            "+c.package+"\n");
 has("workflow_current_branch","workflow.yml.draft","branches: ["+c.branch+"]");
 has("workflow_current_timeout","workflow.yml.draft","timeout-minutes: 75");
 for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])eq("root_and_helpers_alias:"+p,pin(p),pin("helpers/"+p));
 for(const[k,p]of Object.entries(s.digest_paths))eq("plan_current_digest:"+k,plan[k],pin(p).sha256);
 eq("compile_contract_requirements_digest",contract.requirements_sha256,pin("requirements.json").sha256);
 eq("compile_contract_helper_digest",contract.harness_sha256,pin("compile_source/harness/compile_new_module.py").sha256);
 eq("execution_requirements_digest",execution.requirements_sha256,pin("requirements.json").sha256);
 eq("accepted_inventory_digest",accepted.source_inventory_sha256,pin("reference/accepted_source_inventory.json").sha256);
 eq("dependency_requirement_counts",[binding.accepted_dependencies,binding.target_closure,binding.protected_paths,binding.distinct_payloads],[13,14,35,35]);
 eq("acceptance_peer_fields",acceptance.source_api.required_fields,c.source_API_selectors);eq("acceptance_Root_fields",acceptance.Root_source_api.required_fields,c.Root_source_API_selectors);

 const guardChecks=[
 ["compile_source/harness/compile_new_module.py",'if len(rows)!=26 or len({row["path"] for row in rows})!=26'],
 ["compile_source/harness/compile_new_module.py",'if len(rows)!=35 or len({row["path"] for row in rows})!=35'],
 ["compile_source/harness/compile_new_module.py",pin("accepted_imports.json").sha256],
 ["compile_source/harness/compile_new_module.py",pin("compile_source/harness/execution_inputs.json").sha256],
 ["compile_source/harness/compile_new_module.py",'ap.add_argument("--seconds",type=int,default=600)'],
 ["compile_source/harness/compile_new_module.py",'if not 1<=args.seconds<=1200'],
 ["restore_inputs.py","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"],
 ["restore_inputs.py",pin("requirements.json").sha256],
 ["restore_inputs.py",pin("checkout_payload_index.json").sha256],
 ["restore_inputs.py",c.checkout.tree],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes],
 ["restore_inputs.py","index['total_payload_bytes'] == "+c.checkout.bytes],
 ["install_new_source.py",pin("compile_source/first_compile_contract.json").sha256],
 ["install_new_source.py",c.source.sha256],
 ["install_new_source.py","contract['source_boundary_commit']=='"+c.source_commit+"'"],
 ["install_new_source.py","contract['protected_paths']==35"],
 ["require_actual_dependencies.py","source_review['schema'] == '"+c.source_API_schema+"'"],
 ["require_actual_dependencies.py","root_review['schema'] == '"+c.Root_source_API_schema+"'"],
 ["require_actual_dependencies.py","source_review['status'] == '"+c.source_API_status+"'"],
 ["require_actual_dependencies.py","root_review['status'] == '"+c.Root_source_API_status+"'"],
 ["require_actual_dependencies.py","root_review['peer']['commit'] == plan['source_api_review_commit'] == plan['compile_preparation_commit'] == '"+c.source_commit+"'"],
 ["require_actual_dependencies.py","root_review['readiness']['accepted_imports'] == source_review['accepted_imports'] == 13"],
 ["require_actual_dependencies.py","root_review['readiness']['total_closure'] == source_review['total_closure'] == 14"],
 ["require_actual_dependencies.py","root_review['ordered_endpoints'] == source_review['ordered_endpoints'] == plan['endpoints']"],
 ["require_actual_dependencies.py","'compile_timeout_seconds': 600, 'kernel_timeout_seconds': 600, 'axiom_audit_timeout_seconds': 60"],
 ["require_actual_dependencies.py","source_review['direct_imports'] == ['"+c.direct_import+"']"],
 ["run_first_compile.py",pin("plan.json").sha256],
 ["run_first_compile.py","plan['endpoints'] == "+JSON.stringify(c.endpoints)],
 ["run_first_compile.py","plan['first_timeout_seconds'] == 600"],
 ["run_first_compile.py","plan['official_timeout_by_stage'] == {'official_kernel_replay': 600, 'imported_axiom_audit': 60}"],
 ["run_first_compile.py","'--seconds', '600'"],
 ["run_first_compile.py","STATE / 'compile_helper.log', 660,"],
 ["run_first_compile.py","STATE / 'official_wrapper.log', 720,"],
 ["run_first_compile.py","official['fresh_imported_axiom_audits'] == 1 and official['fresh_endpoint_audits'] == 2"],
 ["run_first_compile.py","'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 2"],
 ["official/replay_owned_module.py","TIMEOUTS={'official_kernel_replay':600,'imported_axiom_audit':60}"],
 ["official/run_same_object.py",pin("official/replay_owned_module.py").sha256],
 ["official/run_same_object.py","cr['timeout_seconds'] == 600"],
 ["official/run_same_object.py",JSON.stringify(c.short_endpoints).replaceAll(",",", ")],
 ["official/run_same_object.py","fresh_imported_axiom_audits=1, fresh_endpoint_audits=2"],
 ["official/run_same_object.py","rec['timeout_by_stage'] == {'official_kernel_replay': 600, 'imported_axiom_audit': 60}"]
 ];
 guardChecks.forEach(([p,t],i)=>has("current_consumed_literal:"+i,p,t));
 for(const p of ["run_first_compile.py","require_actual_dependencies.py","install_new_source.py","restore_inputs.py","official/run_same_object.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"])record("no_stale_target_identity:"+p,!/CertifiedPositivePrefixIsolation0001|certified_positive_prefix_isolation_0001|fresh four-endpoint|four exact endpoints/.test(txt(p)),p,"no old operative target or count prose");
 record("no_obsolete_API_selectors",!txt("require_actual_dependencies.py").includes("source_review['reviewed_commit']")&&!txt("require_actual_dependencies.py").includes("root_review['source_commit']"),true,true);
 eq("compile_single_source",plan.planned_new_target_compiles,1);eq("same_object_single_kernel",plan.planned_same_object_kernel_replays,1);eq("single_fresh_audit_process",plan.planned_fresh_imported_axiom_audits,1);
 eq("fresh_two_audited_endpoints",plan.planned_fresh_endpoint_count,2);eq("accepted_import_recompiles",plan.old_import_compiles,0);eq("accepted_proof_replays",plan.old_proof_replays,0);
 for(const p of ["plan.json","source_only_boundary.json","scope_and_acceptance_contract.json","owned_decoder/binding_contract.json"]){eq("inert_execution:"+p,J(p).execution_authorized,false);eq("no_FULL_claim:"+p,J(p).full_kernel_acceptance,false);}
 const named=J("metadata/named_dispatch_fields.json");eq("dispatch27",named.bindings.length,27);
 for(const row of named.bindings)if(row.path==="source_manifest.json")eq("manifest_cycle_explicitly_unbound",row.identity,null);else eq("dispatch_identity:"+row.field,row.identity,pin(row.path));
 eq("decoder37_roles",decoder.roles.length,37);eq("producer37_roles",stdout.roles.length,37);eq("projection37_roles",projection.roles.length,37);
 eq("unique_decoder_roles",new Set(decoder.roles.map(r=>r.role)).size,37);eq("unique_projection_paths",new Set(projection.roles.map(r=>r.canonical_expected_path)).size,37);
 for(let i=0;i<37;i++){const p=projection.roles[i],d=decoder.roles[i],b=stdout.roles[i];eq("role_order:"+i,[p.role,d.role,b.role],[p.role,p.role,p.role]);eq("role_js_expression:"+i,d.javascript_path_expression,p.javascript_expression);eq("role_python_expression:"+i,b.python_path_expression,p.python_expression);has("decoder_role_literal:"+i,"owned_decoder/decode_owned_original.js","['"+p.role+"',"+p.javascript_expression+"]");has("producer_role_literal:"+i,"print_retained_diagnostics.py","('"+p.role+"', "+p.python_expression+", "+p.python_root+")");}
 for(const data of [decoder,stdout])eq("protocol_binding:"+data.schema,data.protocol,c.protocol);
 eq("decoder_exact_source_descriptor",decoder.decoder,{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")});
 eq("producer_exact_source_descriptor",stdout.producer,{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")});
 eq("decoder_future_values_null",[decoder.actual_source_commit,decoder.actual_run_id,decoder.actual_job_id,decoder.actual_provider_workspace,decoder.actual_log_sha256,decoder.actual_log_bytes].every(x=>x===null),true);
 eq("frozen_decoder_caps",[decoder.maximum_original_utf8_bytes,decoder.maximum_file_bytes,decoder.maximum_total_bytes,decoder.chunk_bytes],[67108864,4194304,16777216,3072]);
 has("producer_oversize_retained_status","print_retained_diagnostics.py","RETAINED_IN_ARTIFACT_ONLY_SIZE_BOUND");
 has("always_retained_whole_target_artifact","workflow.yml.draft","include-hidden-files: true");
 has("always_artifact_step","workflow.yml.draft","if: always()");
 has("intake_two_endpoint_semantics","original_intake_contract.json","fresh two-endpoint audit");
 eq("intake_distinct_new_target",intake.prior_failed_scope,null);eq("intake_unchanged_no_payload_before_gate",intake.sequence[3],JSON.parse(donor["original_intake_contract.json"].raw).sequence[3]);
 const dd=txt("owned_decoder/decode_owned_original.js"),od=donor["owned_decoder/decode_owned_original.js"].raw;
 const i1=dd.indexOf("function "+c.decoder_function+"("),i2=od.indexOf("function "+JSON.parse(donor["metadata/current_construction_config.json"].raw).decoder_function+"(");
 record("decoder_accepted_byte_helpers_unchanged",i1>=0&&i2>=0&&dd.slice(0,i1)===od.slice(0,i2),{current_prefix_bytes:i1,donor_prefix_bytes:i2},true);
 for(const d of s.derivations){let current=donor[d.path].raw;eq("derivative_donor_pin:"+d.path,H.pinText(current),d.donor);for(let i=0;i<d.operations.length;i++){const e=d.operations[i],before=current;eq("edit_count:"+d.path+":"+i,current.split(e.from).length-1,e.count);current=current.split(e.from).join(e.to);eq("edit_after_pin:"+d.path+":"+i,H.pinText(current),e.after);let inv=current;for(let k=e.result_offsets.length-1;k>=0;k--)inv=inv.slice(0,e.result_offsets[k])+e.from+inv.slice(e.result_offsets[k]+e.to.length);record("edit_inverse:"+d.path+":"+i,inv===before,{operation:i,path:d.path},true);}record("derivative_current_body:"+d.path,current===txt(d.path),pin(d.path),d.result);eq("derivative_current_pin:"+d.path,H.pinText(current),pin(d.path));}
 const currentFieldSuppliers={...plan,status:c.operations_status,compile_status:c.compile_status,decoder_status:c.decoder_status,namespace:c.namespace,source_proof_unchanged:true,decoder_source_reviewed:true,diagnostic_role_count:37,decoder_function_name:c.decoder_function,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,plan_sha256:pin("plan.json").sha256,coordinator_sha256:pin("run_first_compile.py").sha256,source_manifest_sha256:null,current_Root_source_API_status:c.Root_source_API_status,current_independent_source_API_schema:c.source_API_schema,current_independent_source_API_status:c.source_API_status,parent_source_inventory_commit:c.source_commit,parent_source_inventory_prefix:c.source_prefix,Root_finite_budget_reservation_sha256:c.Root_budget.record.sha256,source_changed:false,finite_certificate_evaluations:0,table_or_transition_evaluations:0,alphabet:"Fin 19",ordered_public_theorems:2,target_object_transport_observed:false};
 for(const[k,v]of Object.entries(s.required_operations_fields))eq("required_current_field:"+k,currentFieldSuppliers[k],v);
 const failures=checks.filter(x=>!x.pass);return{schema:c.base_schema+"-current-source-data-checks-v1",status:failures.length?"REVIEW_FINDINGS":"PASS_CURRENT_STATIC_SOURCE_DATA_BINDINGS",passed:checks.length-failures.length,failed:failures,checks,source_program_calls:0,compiler_calls:0,decoder_calls:0,finite_predicate_calls:0,old_validator_replays:0};
}
return checkThirdPreimageCurrentBindings;
